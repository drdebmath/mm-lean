module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.GraphBlackHole
public import MobilityMatters.Formalization.Bound.GrayHoleExploration.GraphHome
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# As many agents as the maximum degree fail on general graphs (hub task #6273)

For every `d ≥ 4` and every protocol for at most `d` agents that start together and communicate face
to face, there is a port labelling of the graph `G_d` of maximum degree `d` for which the agents do not
explore the component of the home perpetually, when the hole is active in every round.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Fig. 27 p. 57, the graph `G_d` with a port labelling | `Nd`, `gr`, `inst` | DEFINED |
| Thm 66 p. 57, the labelling chosen by the adversary | `exists_labelling` | PROVED |
| Thm 66 p. 57, for a hole that is active in every round | `agents_fail` | PROVED |
| Thm 66 p. 57, the survey's row for a black hole | `graph_black_hole_lb` | PROVED |
| Thm 66 p. 57, the survey's row for a gray hole | `graph_home_lb` | PROVED |

## Proof

The graph has the hole `v`, a cycle `u_0, …, u_{d-1}` and a leaf `w_i` at each `u_i`; every `u_i` is
adjacent to `v`.  A labelling is good up to time `T` (`Inv`) if every leaf `w_i` visited by time `T` has
an agent that was destroyed on the edge from `u_i` to `v` before `T`.  A labelling that is good up to `T`
is made good up to `T + 1` (`inv_step`): at every `u_i` where this fails, exchange the ports to `w_i` and
to `v`.  No agent has used these two ports before, so the run is the same up to time `T`.  There are
finitely many labellings, so one is good up to arbitrarily large times.  All leaves have to be visited,
so `d` different agents are destroyed and nobody is left.

## Declared deviations

* The source fixes the labelling during the run; here the labelling is improved round by round, and the
  finite number of labellings gives a single one.
* The labelling depends on the protocol.  The source states "there exists a port-labeling such that any
  algorithm fails", but its proof also chooses the labelling for the given algorithm.
* The row for the gray hole uses the activation schedule that is always active.
* The memory of the agents is not restricted, and fewer than `d` agents are included.
* The model is not vacuous: `Assemble.GrayHole.nonvacuous` gives an instance that one agent solves.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.GraphDegreeLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models

/-! ## Part 1: the graph -/

/-- The nodes of `G_d`: the cycle nodes `u i`, the leaves `w i`, the hole `v`. -/
inductive Nd (d : ℕ) where
  | u (i : Fin d)
  | w (i : Fin d)
  | v

/-- A port labelling: port `p` of `u i` leads to the hole (`0`), to the leaf (`1`), to the next (`2`) or
to the previous (`3`) cycle node, according to the value at `p`. -/
abbrev Lab (d : ℕ) := Fin d → Equiv.Perm (Fin 4)

section Graph

variable {d : ℕ}

/-- The next cycle node. -/
def nxt (i : Fin d) : Fin d :=
  ⟨if i.val + 1 < d then i.val + 1 else 0, by have := i.isLt; split_ifs <;> omega⟩

/-- The previous cycle node. -/
def prv (i : Fin d) : Fin d :=
  ⟨if i.val = 0 then d - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

/-- Going to the previous cycle node and then to the next returns to the starting node `i`, for every `i : Fin d` (no bound on `d` is needed). -/
theorem nxt_prv (i : Fin d) : nxt (prv i) = i := by
  have := i.isLt
  apply Fin.ext
  simp only [nxt, prv]
  split_ifs <;> omega

/-- Going to the next cycle node and then to the previous returns to the starting node `i`, for every `i : Fin d` (no bound on `d` is needed). -/
theorem prv_nxt (i : Fin d) : prv (nxt i) = i := by
  have := i.isLt
  apply Fin.ext
  by_cases h : i.val + 1 < d
  · simp [nxt, prv, h]
  · simp only [nxt, prv, h, ite_false, ite_true]
    omega

/-- Under `hd : 4 ≤ d`, the next cycle node `nxt i` differs from the previous cycle node `prv i` for every `i : Fin d`. The bound `hd` is the standing assumption of the file; `3 ≤ d` would be enough here. -/
theorem nxt_ne_prv (hd : 4 ≤ d) (i : Fin d) : nxt i ≠ prv i := by
  have := i.isLt
  intro h
  have h := congrArg Fin.val h
  simp only [nxt, prv] at h
  split_ifs at h <;> omega

/-- Under `hd : 4 ≤ d`, the next cycle node `nxt i` differs from `i` itself for every `i : Fin d`. -/
theorem nxt_ne (hd : 4 ≤ d) (i : Fin d) : nxt i ≠ i := by
  have := i.isLt
  intro h
  have h := congrArg Fin.val h
  simp only [nxt] at h
  split_ifs at h <;> omega

/-- Under `hd : 4 ≤ d`, the previous cycle node `prv i` differs from `i` itself for every `i : Fin d`. -/
theorem prv_ne (hd : 4 ≤ d) (i : Fin d) : prv i ≠ i := by
  have := i.isLt
  intro h
  have h := congrArg Fin.val h
  simp only [prv] at h
  split_ifs at h <;> omega

/-- The neighbour of `u i` in each direction. -/
def tgt (i : Fin d) : Fin 4 → Nd d
  | 0 => .v
  | 1 => .w i
  | 2 => .u (nxt i)
  | 3 => .u (prv i)

/-- The port at that neighbour. -/
def back (σ : Lab d) (i : Fin d) : Fin 4 → ℕ
  | 0 => i.val
  | 1 => 0
  | 2 => ((σ (nxt i)).symm 3).val
  | 3 => ((σ (prv i)).symm 2).val

/-- The degrees. -/
def deg : Nd d → ℕ
  | .u _ => 4
  | .w _ => 1
  | .v => d

/-- The neighbour through a port. -/
def nb (σ : Lab d) : Nd d → ℕ → Nd d
  | .u i, p => if h : p < 4 then tgt i (σ i ⟨p, h⟩) else .v
  | .w i, _ => .u i
  | .v, p => if h : p < d then .u ⟨p, h⟩ else .v

/-- The port at the other end. -/
def rv (σ : Lab d) : Nd d → ℕ → ℕ
  | .u i, p => if h : p < 4 then back σ i (σ i ⟨p, h⟩) else 0
  | .w i, _ => ((σ i).symm 1).val
  | .v, p => if h : p < d then ((σ ⟨p, h⟩).symm 0).val else 0

/-- Under `hd : 4 ≤ d`, `tgt i` is injective: the four directions at `u i` lead to four distinct neighbours (the hole `v`, the leaf `w i`, and the next and previous cycle nodes). -/
theorem tgt_inj (hd : 4 ≤ d) (i : Fin d) : Function.Injective (tgt i) := by
  have h1 := nxt_ne_prv hd i
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [tgt]

/-- Under `hd : 4 ≤ d`, every node `x : Nd d` has degree at most `d`: cycle nodes have degree `4`, leaves degree `1`, and the hole `v` degree `d`. -/
theorem deg_le (hd : 4 ≤ d) (x : Nd d) : deg x ≤ d := by
  cases x <;> simp only [deg] <;> omega

/-- Under `hd : 4 ≤ d`, the return port `rv σ x p` is always below `d`, for every labelling `σ`, node `x` and port `p` (including ports at or above the degree of `x`: there `rv` returns `0` at `u i` and `v`, and the return port of the only edge at a leaf `w i`). -/
theorem rv_lt (hd : 4 ≤ d) (σ : Lab d) (x : Nd d) (p : ℕ) : rv σ x p < d := by
  have key : ∀ q : Fin 4, q.val < d := fun q => lt_of_lt_of_le q.isLt hd
  cases x with
  | u i =>
    simp only [rv]
    split_ifs with h
    · generalize σ i ⟨p, h⟩ = r
      fin_cases r
      · exact i.isLt
      · show 0 < d
        omega
      · exact key _
      · exact key _
    · omega
  | w i => exact key _
  | v =>
    simp only [rv]
    split_ifs
    · exact key _
    · omega

/-- Under `hd : 4 ≤ d`, a port `p` below the degree of `x` (`hp : p < deg x`) never leads back to `x` itself: `nb σ x p ≠ x` for every labelling `σ`. -/
theorem nb_ne (hd : 4 ≤ d) (σ : Lab d) (x : Nd d) (p : ℕ) (hp : p < deg x) : nb σ x p ≠ x := by
  cases x with
  | u i =>
    have hp : p < 4 := hp
    simp only [nb, dite_eq_left hp]
    generalize σ i ⟨p, hp⟩ = r
    have h1 := nxt_ne hd i
    have h2 := prv_ne hd i
    fin_cases r <;> simp [tgt, h1, h2]
  | w i => simp [nb]
  | v =>
    have hp : p < d := hp
    simp [nb, hp]

/-- Under `hd : 4 ≤ d`, distinct ports below the degree of `x` lead to distinct neighbours: if `p < deg x`, `q < deg x` and `nb σ x p = nb σ x q`, then `p = q`, for every labelling `σ`. -/
theorem nb_inj (hd : 4 ≤ d) (σ : Lab d) (x : Nd d) (p q : ℕ) (hp : p < deg x) (hq : q < deg x)
    (h : nb σ x p = nb σ x q) : p = q := by
  cases x with
  | u i =>
    have hp : p < 4 := hp
    have hq : q < 4 := hq
    simp only [nb, dite_eq_left hp, dite_eq_left hq] at h
    exact congrArg Fin.val ((σ i).injective (tgt_inj hd i h))
  | w i =>
    have hp : p < 1 := hp
    have hq : q < 1 := hq
    omega
  | v =>
    have hp : p < d := hp
    have hq : q < d := hq
    simp only [nb, dite_eq_left hp, dite_eq_left hq, Nd.u.injEq, Fin.mk.injEq] at h
    exact h

/-- The two ends of an edge fit together. -/
theorem rv_spec (σ : Lab d) (x : Nd d) (p : ℕ) (hp : p < deg x) :
    rv σ x p < deg (nb σ x p) ∧ nb σ (nb σ x p) (rv σ x p) = x := by
  have key : ∀ (j : Fin d) (r : Fin 4), nb σ (.u j) ((σ j).symm r).val = tgt j r := by
    intro j r
    have h : ((σ j).symm r).val < 4 := Fin.isLt _
    simp only [nb, dite_eq_left h, Fin.eta, Equiv.apply_symm_apply]
  cases x with
  | u i =>
    have hp : p < 4 := hp
    simp only [nb, rv, dite_eq_left hp]
    generalize σ i ⟨p, hp⟩ = r
    fin_cases r
    · refine ⟨i.isLt, ?_⟩
      show (if h : i.val < d then Nd.u ⟨i.val, h⟩ else .v) = _
      rw [dite_eq_left i.isLt]
    · exact ⟨Nat.one_pos, rfl⟩
    · refine ⟨Fin.isLt ((σ (nxt i)).symm 3), (key (nxt i) 3).trans ?_⟩
      show Nd.u (prv (nxt i)) = _
      rw [prv_nxt]
    · refine ⟨Fin.isLt ((σ (prv i)).symm 2), (key (prv i) 2).trans ?_⟩
      show Nd.u (nxt (prv i)) = _
      rw [nxt_prv]
  | w i => exact ⟨Fin.isLt ((σ i).symm 1), key i 1⟩
  | v =>
    have hp : p < d := hp
    simp only [nb, rv, dite_eq_left hp]
    exact ⟨Fin.isLt ((σ ⟨p, hp⟩).symm 0), key ⟨p, hp⟩ 0⟩

/-- The number of a node. -/
def enc : Nd d → Fin (2 * d + 1)
  | .u i => ⟨i.val, by omega⟩
  | .w i => ⟨d + i.val, by omega⟩
  | .v => ⟨2 * d, by omega⟩

/-- The node with a number. -/
def dec (x : Fin (2 * d + 1)) : Nd d :=
  if h : x.val < d then .u ⟨x.val, h⟩ else
    if h' : x.val < 2 * d then .w ⟨x.val - d, by omega⟩ else .v

/-- `dec` is a left inverse of `enc`: decoding the number assigned by `enc` to a node `x : Nd d` recovers `x`. -/
theorem dec_enc (x : Nd d) : dec (enc x) = x := by
  cases x with
  | u i => simp [dec, enc]
  | w i =>
    have := i.isLt
    have h1 : ¬ d + i.val < d := by omega
    have h2 : d + i.val < 2 * d := by omega
    simp [dec, enc, h2]
  | v =>
    have h1 : ¬ 2 * d < d := by omega
    simp [dec, enc, h1]

/-- `enc` is a right inverse of `dec`: encoding the node decoded from a number `x : Fin (2 * d + 1)` recovers `x`. -/
theorem enc_dec (x : Fin (2 * d + 1)) : enc (dec x) = x := by
  have := x.isLt
  apply Fin.ext
  unfold dec
  split_ifs <;> simp only [enc] <;> omega

/-- The encoding `enc` is injective: if two nodes `x y : Nd d` have the same number, `enc x = enc y`, then `x = y`. The hypothesis `h` is exactly that equality of numbers. -/
theorem enc_inj {x y : Nd d} (h : enc x = enc y) : x = y := by
  rw [← dec_enc x, h, dec_enc]

/-- The characterisation of `dec` by `enc`: for `x : Fin (2 * d + 1)` and `y : Nd d`, decoding `x` gives `y` if and only if `x` is the number `enc y` assigned to `y`. -/
theorem dec_eq {x : Fin (2 * d + 1)} {y : Nd d} : dec x = y ↔ x = enc y :=
  ⟨fun h => by rw [← h, enc_dec], fun h => by rw [h, dec_enc]⟩

/-- **The graph `G_d`** with the port labelling `σ`. -/
def gr (hd : 4 ≤ d) (σ : Lab d) : PortGraph (Fin (2 * d + 1)) d where
  degree x := deg (dec x)
  degree_le x := deg_le hd _
  nbr x p := enc (nb σ (dec x) p.val)
  nbr_inj x p q hp hq hpq h := hpq (Fin.ext (nb_inj hd σ _ _ _ hp hq (enc_inj h)))
  rev x p := ⟨rv σ (dec x) p.val, rv_lt hd σ _ _⟩
  rev_valid x p hp := by
    rw [dec_enc]
    exact (rv_spec σ _ _ hp).1
  rev_spec x p hp := by
    rw [dec_enc, (rv_spec σ _ _ hp).2, enc_dec]

/-- A move on the nodes of `G_d`. -/
def go (σ : Lab d) (x : Nd d) (e : Option ℕ) : Option ℕ → Nd d × Option ℕ
  | none => (x, e)
  | some p => if p < deg x then (nb σ x p, some (rv σ x p)) else (x, e)

/-- The bridge between the port graph and the node-level move: under `hd : 4 ≤ d`, moving in `gr hd σ` from the encoded node `x` with entry `e` on move `m` gives the encoded first component of `go σ (dec x) e m` and the same second component, where `go` moves to `nb σ _ p` with return port `rv σ _ p` for a valid port `p` and stays put otherwise. -/
theorem moveTo_gr (hd : 4 ≤ d) (σ : Lab d) (x : Fin (2 * d + 1)) (e m : Option ℕ) :
    moveTo (gr hd σ) x e m = (enc (go σ (dec x) e m).1, (go σ (dec x) e m).2) := by
  cases m with
  | none => simp [moveTo, go, enc_dec]
  | some p =>
    by_cases hp : p < deg (dec x)
    · have hp' : p < (gr hd σ).degree x := hp
      simp only [moveTo, go, dite_eq_left hp', ite_eq_left hp]
      rfl
    · have hp' : ¬ p < (gr hd σ).degree x := hp
      simp only [moveTo, go, dite_eq_right hp', ite_eq_right hp, enc_dec]

/-- Under `hd : 4 ≤ d`, a port `p` below the degree of `x` (`hp : p < deg x`) makes the encoded neighbour adjacent in `gr hd σ`: `enc x` is adjacent to `enc (nb σ x p)`, witnessed by port `p` itself. -/
theorem adj_gr (hd : 4 ≤ d) (σ : Lab d) (x : Nd d) (p : ℕ) (hp : p < deg x) :
    Papers.BlackHoleModel.Adj (gr hd σ) (enc x) (enc (nb σ x p)) := by
  refine ⟨⟨p, lt_of_lt_of_le hp (deg_le hd x)⟩, ?_, ?_⟩
  · show p < deg (dec (enc x))
    rw [dec_enc]
    exact hp
  · show enc (nb σ (dec (enc x)) p) = _
    rw [dec_enc]

/-- Under `hd : 4 ≤ d`, every direction `r : Fin 4` at the cycle node `u i` is realised in `gr hd σ`: `enc (.u i)` is adjacent to `enc (tgt i r)`, via the port `(σ i).symm r` that `σ i` sends to `r`. -/
theorem adj_tgt (hd : 4 ≤ d) (σ : Lab d) (i : Fin d) (r : Fin 4) :
    Papers.BlackHoleModel.Adj (gr hd σ) (enc (.u i)) (enc (tgt i r)) := by
  have h : ((σ i).symm r).val < 4 := Fin.isLt _
  have := adj_gr hd σ (.u i) ((σ i).symm r).val h
  simpa only [nb, dite_eq_left h, Fin.eta, Equiv.apply_symm_apply] using this

/-- Without the hole, all cycle nodes are reached from `u 0`. -/
theorem reach_u (hd : 4 ≤ d) (σ : Lab d) : ∀ m (hm : m < d),
    Reach (gr hd σ) (enc .v) (enc (.u ⟨0, by omega⟩)) (enc (.u ⟨m, hm⟩))
  | 0, _ => .refl
  | m + 1, hm => by
    refine (reach_u hd σ m (by omega)).tail ⟨fun h => ?_, fun h => ?_, ?_⟩
    · exact absurd (enc_inj h) (by simp)
    · exact absurd (enc_inj h) (by simp)
    · have h := adj_tgt hd σ ⟨m, by omega⟩ 2
      have e : tgt (⟨m, by omega⟩ : Fin d) 2 = .u ⟨m + 1, hm⟩ := by
        simp [tgt, nxt, hm]
      rwa [e] at h

/-- Under `hd : 4 ≤ d`, the leaf `w i` is reached from the home cycle node `u 0` in `gr hd σ` with the hole `enc .v` as the first argument of `Reach`, by going around the cycle to `u i` and then along direction `1` to the leaf. -/
theorem reach_w (hd : 4 ≤ d) (σ : Lab d) (i : Fin d) :
    Reach (gr hd σ) (enc .v) (enc (.u ⟨0, by omega⟩)) (enc (.w i)) := by
  refine (reach_u hd σ i.val i.isLt).tail ⟨fun h => ?_, fun h => ?_, adj_tgt hd σ i 1⟩
  · exact absurd (enc_inj h) (by simp)
  · exact absurd (enc_inj h) (by simp)

/-- Under `hd : 4 ≤ d`, `gr hd σ` is connected in the sense of `PConnected`: every two nodes `x y : Fin (2 * d + 1)` are joined by a chain of `Papers.BlackHoleModel.Adj (gr hd σ)` steps, routed through `enc (.u ⟨0, _⟩)`. -/
theorem connected (hd : 4 ≤ d) (σ : Lab d) : PConnected (gr hd σ) := by
  have weak : ∀ {x y}, Reach (gr hd σ) (enc .v) x y →
      Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr hd σ)) x y := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail h.2.2
  have both : ∀ x : Nd d, Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr hd σ))
        (enc (.u ⟨0, by omega⟩)) (enc x) ∧
      Relation.ReflTransGen (Papers.BlackHoleModel.Adj (gr hd σ))
        (enc x) (enc (.u ⟨0, by omega⟩)) := by
    intro x
    cases x with
    | u i => exact ⟨weak (reach_u hd σ i.val i.isLt), weak (reach_symm (reach_u hd σ i.val i.isLt))⟩
    | w i => exact ⟨weak (reach_w hd σ i), weak (reach_symm (reach_w hd σ i))⟩
    | v =>
      have h := adj_tgt hd σ ⟨0, by omega⟩ 0
      exact ⟨.single h, .single (adj_symm h)⟩
  intro x y
  have h1 := (both (dec x)).2
  have h2 := (both (dec y)).1
  rw [enc_dec] at h1 h2
  exact h1.trans h2

/-- Under `hd : 4 ≤ d`, `gr hd σ` has no loops: no port `p` below the degree of a node leads back to that same node, as required by `Papers.BlackHoleModel.NoLoops`. -/
theorem noLoops (hd : 4 ≤ d) (σ : Lab d) : Papers.BlackHoleModel.NoLoops (gr hd σ) := by
  intro x p hp h
  exact nb_ne hd σ (dec x) p.val hp ((dec_eq.2 h.symm).symm)

/-! ## Part 2: the exchange of two ports -/

open Classical in
/-- Exchange the ports to the hole and to the leaf at the nodes `u i`, `i ∈ I`. -/
noncomputable def sw (I : Fin d → Prop) (σ : Lab d) : Lab d :=
  fun i => if I i then (σ i).trans (Equiv.swap 0 1) else σ i

variable {I : Fin d → Prop} {σ : Lab d}

/-- The exchange `sw I σ` leaves the labelling unchanged at a cycle node `i` outside the set `I`: if `h : ¬ I i`, then `sw I σ i = σ i`. -/
theorem sw_out {i : Fin d} (h : ¬ I i) : sw I σ i = σ i := ite_eq_right h

/-- The exchange `sw I σ` at a cycle node `i` inside the set `I` swaps the values at ports `0` and `1`: if `h : I i`, then for every `p : Fin 4`, `sw I σ i p = Equiv.swap 0 1 (σ i p)`. -/
theorem sw_in {i : Fin d} (h : I i) (p : Fin 4) : sw I σ i p = Equiv.swap 0 1 (σ i p) := by
  unfold sw
  rw [ite_eq_left h]
  rfl

/-- The exchange `sw I σ` does not change the preimage of a direction `r : Fin 4` other than `0` and `1`: if `h0 : r ≠ 0` and `h1 : r ≠ 1`, then `(sw I σ i).symm r = (σ i).symm r`, whether or not `i ∈ I`. -/
theorem sw_symm (i : Fin d) {r : Fin 4} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    (sw I σ i).symm r = (σ i).symm r := by
  by_cases h : I i
  · rw [Equiv.symm_apply_eq, sw_in h, Equiv.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne h0 h1]
  · rw [sw_out h]

/-- The return port is unaffected by the exchange: for every cycle node `i` and direction `r : Fin 4`, `back (sw I σ) i r = back σ i r`, since `back` uses only directions `0` and `1` directly and the preimages of `2` and `3`, which `sw` leaves fixed. -/
theorem back_sw (i : Fin d) (r : Fin 4) : back (sw I σ) i r = back σ i r := by
  fin_cases r
  · rfl
  · rfl
  · exact congrArg Fin.val (sw_symm (nxt i) (by decide) (by decide))
  · exact congrArg Fin.val (sw_symm (prv i) (by decide) (by decide))

/-- A move that does not use an exchanged port is unchanged. -/
theorem go_sw {x : Nd d} {e m : Option ℕ} (hx : x ≠ .v) (hw : ∀ i, I i → x ≠ .w i)
    (hu : ∀ i, I i → x = .u i → (go σ x e m).1 ≠ .v ∧ (go σ x e m).1 ≠ .w i) :
    go (sw I σ) x e m = go σ x e m := by
  cases m with
  | none => rfl
  | some p =>
    by_cases hp : p < deg x
    · simp only [go, ite_eq_left hp] at hu ⊢
      cases x with
      | u i =>
        have hp : p < 4 := hp
        have e1 : sw I σ i ⟨p, hp⟩ = σ i ⟨p, hp⟩ := by
          by_cases hi : I i
          · have h := hu i hi rfl
            simp only [nb, dite_eq_left hp] at h
            rw [sw_in hi]
            refine Equiv.swap_apply_of_ne_of_ne (fun h0 => h.1 ?_) (fun h0 => h.2 ?_) <;>
              rw [h0] <;> rfl
          · rw [sw_out hi]
        simp only [nb, rv, dite_eq_left hp, e1, back_sw]
      | w i =>
        have e1 : sw I σ i = σ i := sw_out fun hi => hw i hi rfl
        simp only [nb, rv, e1]
      | v => exact absurd rfl hx
    · simp only [go, ite_eq_right hp]

/-- A leaf is entered from its cycle node. -/
theorem go_leaf {x : Nd d} {e m : Option ℕ} {i : Fin d} (h : (go σ x e m).1 = .w i) :
    x = .w i ∨ x = .u i := by
  cases m with
  | none => exact .inl h
  | some p =>
    by_cases hp : p < deg x
    · simp only [go, ite_eq_left hp] at h
      cases x with
      | u j =>
        have hp : p < 4 := hp
        simp only [nb, dite_eq_left hp] at h
        generalize σ j ⟨p, hp⟩ = r at h
        fin_cases r <;> simp_all [tgt]
      | w j => simp [nb] at h
      | v =>
        have hp : p < d := hp
        simp [nb, hp] at h
    · simp only [go, ite_eq_right hp] at h
      exact .inl h

/-- After the exchange, a move to the leaf was a move into the hole. -/
theorem go_sw_leaf {e m : Option ℕ} {i : Fin d} (hi : I i)
    (h : (go (sw I σ) (.u i) e m).1 = .w i) : (go σ (.u i) e m).1 = .v := by
  cases m with
  | none => simp [go] at h
  | some p =>
    by_cases hp : p < 4
    · have hp' : p < deg (Nd.u i) := hp
      simp only [go, ite_eq_left hp', nb, dite_eq_left hp, sw_in hi] at h ⊢
      generalize σ i ⟨p, hp⟩ = r at h ⊢
      fin_cases r
      · rfl
      · exact absurd h (by simp [tgt])
      · have e2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
        exact absurd h (by simp [tgt, e2])
      · have e3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
        exact absurd h (by simp [tgt, e3])
    · have hp' : ¬ p < deg (Nd.u i) := hp
      simp [go, ite_eq_right hp'] at h

end Graph

/-! ## Part 3: the run -/

section Run

variable {d k : ℕ} (hd : 4 ≤ d) (P : Proto) (hk : HoleKind) (ha : HoleAdv)

/-- The environment: face-to-face communication, honest agents, the hole `v`. -/
def En (k : ℕ) (σ : Lab d) : Env (2 * d + 1) d k :=
  ⟨gr hd σ, enc .v, hk, .none, P, ∅, advIdle, ha⟩

/-- The move that agent `a` chooses; it does not depend on the labelling. -/
def mv (t : ℕ) (c : Config (2 * d + 1) k) (a : Fin k) : Option ℕ :=
  ((En hd P hk ha k fun _ => 1).res t c a).2.move

/-- Where agent `a` goes. -/
def nx (σ : Lab d) (t : ℕ) (c : Config (2 * d + 1) k) (a : Fin k) : Nd d × Option ℕ :=
  go σ (dec (c.pos a)) (c.entry a) (mv hd P hk ha t c a)

/-- The run from the home `u 0`. -/
def Rn (k : ℕ) (σ : Lab d) : ℕ → Config (2 * d + 1) k :=
  (En hd P hk ha k σ).run
    (initConfig .none .none P (enc (.u ⟨0, by omega⟩)) fun _ => enc (.u ⟨0, by omega⟩))

variable {hd P hk ha}

theorem dest_En (σ : Lab d) (t : ℕ) (c : Config (2 * d + 1) k) (a : Fin k) :
    (En hd P hk ha k σ).dest t c a = (enc (nx hd P hk ha σ t c a).1, (nx hd P hk ha σ t c a).2) := by
  have h : (En hd P hk ha k σ).dest t c a =
      moveTo (gr hd σ) (c.pos a) (c.entry a) (mv hd P hk ha t c a) := by
    unfold Env.dest
    rw [ite_eq_right (show a ∉ (En hd P hk ha k σ).B from Finset.notMem_empty a)]
    rfl
  rw [h, moveTo_gr]
  rfl

theorem up_En (hact : ∀ t, (En hd P hk ha k fun _ => 1).active t = true) (σ : Lab d) (t : ℕ)
    (c : Config (2 * d + 1) k) (a : Fin k) :
    (En hd P hk ha k σ).up t c a = true ↔ c.alive a = true ∧ dec (c.pos a) ≠ .v := by
  have h1 : (En hd P hk ha k σ).active t = true := hact t
  have h2 : a ∉ (En hd P hk ha k σ).B := Finset.notMem_empty a
  have h3 : (En hd P hk ha k σ).g = enc .v := rfl
  simp [Env.up, h1, h2, h3, dec_eq]

/-- Two labellings that move every agent in the same way have the same round. -/
theorem round_congr {σ σ' : Lab d} {t : ℕ} {c : Config (2 * d + 1) k}
    (h : ∀ a, (En hd P hk ha k σ).up t c a = true →
      nx hd P hk ha σ' t c a = nx hd P hk ha σ t c a) :
    (En hd P hk ha k σ').round t c = (En hd P hk ha k σ).round t c := by
  have hu : ∀ a, (En hd P hk ha k σ').up t c a = (En hd P hk ha k σ).up t c a := fun _ => rfl
  have hD : ∀ a, (En hd P hk ha k σ).up t c a = true →
      (En hd P hk ha k σ').dest t c a = (En hd P hk ha k σ).dest t c a := by
    intro a ha'
    rw [dest_En, dest_En, h a ha']
  unfold Env.round
  rw [Config.mk.injEq]
  refine ⟨funext fun a => ?_, funext fun a => ?_, funext fun a => ?_, rfl, rfl, rfl, rfl⟩
  · rw [hu a]
    split_ifs with h1
    · rw [hD a h1]
    · rfl
  · rw [hu a]
    cases h1 : (En hd P hk ha k σ).up t c a with
    | false => rfl
    | true =>
      rw [hD a h1]
      rfl
  · rw [hu a]
    split_ifs with h1
    · rw [hD a h1]
    · rfl

variable (hact : ∀ t, (En hd P hk ha k fun _ => 1).active t = true)
include hact

theorem alive_succ (σ : Lab d) (t : ℕ) (a : Fin k) :
    (Rn hd P hk ha k σ (t + 1)).alive a = true ↔
      ((Rn hd P hk ha k σ t).alive a = true ∧ dec ((Rn hd P hk ha k σ t).pos a) ≠ .v) ∧
        (nx hd P hk ha σ t (Rn hd P hk ha k σ t) a).1 ≠ .v := by
  have h1 : (En hd P hk ha k σ).active t = true := hact t
  have h2 : a ∉ (En hd P hk ha k σ).B := Finset.notMem_empty a
  have h : (Rn hd P hk ha k σ (t + 1)).alive a =
      ((En hd P hk ha k σ).up t (Rn hd P hk ha k σ t) a &&
        (decide (a ∈ (En hd P hk ha k σ).B) || !(En hd P hk ha k σ).active t ||
          decide (((En hd P hk ha k σ).dest t (Rn hd P hk ha k σ t) a).1 ≠ enc .v))) := rfl
  rw [h, Bool.and_eq_true, up_En hact, dest_En, h1, decide_eq_false h2]
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
  exact and_congr_right fun _ => not_congr ⟨enc_inj, congrArg enc⟩

theorem pos_succ (σ : Lab d) (t : ℕ) (a : Fin k)
    (h : (Rn hd P hk ha k σ (t + 1)).alive a = true) :
    dec ((Rn hd P hk ha k σ (t + 1)).pos a) =
      (nx hd P hk ha σ t (Rn hd P hk ha k σ t) a).1 := by
  have hu := (up_En hact σ t _ a).2 ((alive_succ hact σ t a).1 h).1
  have h1 : (Rn hd P hk ha k σ (t + 1)).pos a =
      if (En hd P hk ha k σ).up t (Rn hd P hk ha k σ t) a = true then
        ((En hd P hk ha k σ).dest t (Rn hd P hk ha k σ t) a).1
      else (Rn hd P hk ha k σ t).pos a := rfl
  rw [h1, ite_eq_left hu, dest_En, dec_enc]

theorem alive_mono (σ : Lab d) (a : Fin k) {s t : ℕ} (hst : s ≤ t)
    (h : (Rn hd P hk ha k σ t).alive a = true) : (Rn hd P hk ha k σ s).alive a = true := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih ((alive_succ hact σ t a).1 h).1.1

omit hact

variable (hd P hk ha k)

/-- The leaf `w i` is visited at time `t`. -/
def Vis (σ : Lab d) (t : ℕ) (i : Fin d) : Prop :=
  ∃ a, (Rn hd P hk ha k σ t).alive a = true ∧ dec ((Rn hd P hk ha k σ t).pos a) = .w i

/-- Agent `a` is destroyed in round `s` on the edge from `u i` to the hole. -/
def Die (σ : Lab d) (s : ℕ) (i : Fin d) (a : Fin k) : Prop :=
  (Rn hd P hk ha k σ s).alive a = true ∧ dec ((Rn hd P hk ha k σ s).pos a) = .u i ∧
    (nx hd P hk ha σ s (Rn hd P hk ha k σ s) a).1 = .v

/-- The labelling `σ` is good up to time `T`: every leaf visited by then has cost an agent. -/
def Inv (σ : Lab d) (T : ℕ) : Prop :=
  ∀ i, (∃ t ≤ T, Vis k hd P hk ha σ t i) → ∃ s < T, ∃ a, Die k hd P hk ha σ s i a

variable {hd P hk ha k}
include hact

/-- **One more round**: exchange two unused ports where the labelling is not good. -/
theorem inv_step {σ : Lab d} {T : ℕ} (h : Inv k hd P hk ha σ T) :
    ∃ σ', Inv k hd P hk ha σ' (T + 1) := by
  let I : Fin d → Prop := fun i =>
    (∃ t ≤ T + 1, Vis k hd P hk ha σ t i) ∧ ¬ ∃ s < T + 1, ∃ a, Die k hd P hk ha σ s i a
  have noVis : ∀ i, I i → ∀ t ≤ T, ¬ Vis k hd P hk ha σ t i := by
    intro i hi t ht hv
    obtain ⟨s, hs, hD⟩ := h i ⟨t, ht, hv⟩
    exact hi.2 ⟨s, by omega, hD⟩
  -- before time `T` no agent uses an exchanged port
  have same : ∀ t, t < T → ∀ a, (En hd P hk ha k σ).up t (Rn hd P hk ha k σ t) a = true →
      nx hd P hk ha (sw I σ) t (Rn hd P hk ha k σ t) a =
        nx hd P hk ha σ t (Rn hd P hk ha k σ t) a := by
    intro t ht a hu
    have hu' := (up_En hact σ t _ a).1 hu
    refine go_sw hu'.2 (fun i hi hx => noVis i hi t ht.le ⟨a, hu'.1, hx⟩) fun i hi hx => ?_
    have h0 : (nx hd P hk ha σ t (Rn hd P hk ha k σ t) a).1 ≠ .v :=
      fun h0 => hi.2 ⟨t, by omega, a, hu'.1, hx, h0⟩
    refine ⟨h0, fun h1 => noVis i hi (t + 1) ht ⟨a, ?_, ?_⟩⟩
    · exact (alive_succ hact σ t a).2 ⟨hu', h0⟩
    · rw [pos_succ hact σ t a ((alive_succ hact σ t a).2 ⟨hu', h0⟩)]
      exact h1
  have run : ∀ t, t ≤ T → Rn hd P hk ha k (sw I σ) t = Rn hd P hk ha k σ t := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have e : Rn hd P hk ha k (sw I σ) (t + 1) =
          (En hd P hk ha k (sw I σ)).round t (Rn hd P hk ha k (sw I σ) t) := rfl
      rw [e, ih (by omega), round_congr (same t (by omega))]
      rfl
  refine ⟨sw I σ, fun i hv => ?_⟩
  -- a leaf visited in the new run was visited in the old one, and is not exchanged
  have old : ¬ I i ∧ ∃ t ≤ T + 1, Vis k hd P hk ha σ t i := by
    obtain ⟨t, ht, a, h1, h2⟩ := hv
    by_cases htT : t ≤ T
    · rw [run t htT] at h1 h2
      exact ⟨fun hi => noVis i hi t htT ⟨a, h1, h2⟩, t, ht, a, h1, h2⟩
    obtain rfl : t = T + 1 := by omega
    have h3 := (alive_succ hact _ T a).1 h1
    rw [pos_succ hact _ T a h1] at h2
    rw [run T le_rfl] at h2 h3
    rcases go_leaf h2 with hx | hx
    · exact ⟨fun hi => noVis i hi T le_rfl ⟨a, h3.1.1, hx⟩, T, by omega, a, h3.1.1, hx⟩
    · have hi : ¬ I i := by
        intro hi
        refine hi.2 ⟨T, by omega, a, h3.1.1, hx, ?_⟩
        unfold nx at h2 ⊢
        rw [hx] at h2 ⊢
        exact go_sw_leaf hi h2
      have e : nx hd P hk ha (sw I σ) T (Rn hd P hk ha k σ T) a =
          nx hd P hk ha σ T (Rn hd P hk ha k σ T) a := by
        refine go_sw h3.1.2 (fun j _ hj => ?_) fun j hj hj' => ?_
        · rw [hx] at hj
          exact absurd hj (by simp)
        · rw [hx] at hj'
          obtain rfl : i = j := by simpa using hj'
          exact absurd hj hi
      rw [e] at h2 h3
      have h4 := (alive_succ hact σ T a).2 h3
      exact ⟨hi, T + 1, le_rfl, a, h4, by rw [pos_succ hact σ T a h4]; exact h2⟩
  obtain ⟨hi, hv'⟩ := old
  obtain ⟨s, hs, a, h1, h2, h3⟩ : ∃ s < T + 1, ∃ a, Die k hd P hk ha σ s i a := by
    by_contra hno
    exact hi ⟨hv', hno⟩
  refine ⟨s, hs, a, ?_⟩
  unfold Die
  rw [run s (by omega)]
  refine ⟨h1, h2, ?_⟩
  have e : nx hd P hk ha (sw I σ) s (Rn hd P hk ha k σ s) a =
      nx hd P hk ha σ s (Rn hd P hk ha k σ s) a := by
    refine go_sw (by rw [h2]; simp) (fun j _ hj => ?_) fun j hj hj' => ?_
    · rw [h2] at hj
      exact absurd hj (by simp)
    · rw [h2] at hj'
      obtain rfl : i = j := by simpa using hj'
      exact absurd hj hi
  rw [e]
  exact h3

/-- **The labelling of the adversary** ([Bhattacharya2025Perpetual] Thm 66 p. 57): every leaf that is
ever visited has cost an agent. -/
theorem exists_labelling :
    ∃ σ : Lab d, ∀ i, (∃ t, Vis k hd P hk ha σ t i) → ∃ s a, Die k hd P hk ha σ s i a := by
  have all : ∀ T, ∃ σ : Lab d, Inv k hd P hk ha σ T := by
    intro T
    induction T with
    | zero =>
      refine ⟨fun _ => 1, fun i => ?_⟩
      rintro ⟨t, ht, a, -, h⟩
      obtain rfl : t = 0 := by omega
      have h : dec (enc (Nd.u (⟨0, by omega⟩ : Fin d))) = .w i := h
      rw [dec_enc] at h
      exact absurd h (by simp)
    | succ T ih =>
      obtain ⟨σ, h⟩ := ih
      exact inv_step hact h
  by_contra hno
  push Not at hno
  choose i hv hD using hno
  choose t ht using hv
  obtain ⟨σ, h⟩ := all (Finset.univ.sup t)
  obtain ⟨s, -, a, hs⟩ := h (i σ) ⟨t σ, Finset.le_sup (Finset.mem_univ σ), ht σ⟩
  exact hD σ s a hs

end Run

/-! ## Part 4: the rows -/

/-- The graph `G_d` with `k` agents at `u 0`. -/
def inst {d : ℕ} (hd : 4 ≤ d) (k : ℕ) (σ : Lab d) : GHInst where
  n := 2 * d + 1
  D := d
  G := gr hd σ
  noLoops := noLoops hd σ
  connected := connected hd σ
  h := enc (.u ⟨0, by omega⟩)
  g := enc .v
  hole_ne_home h := absurd (enc_inj h) (by simp)
  k := k
  f := 0
  start _ := enc (.u ⟨0, by omega⟩)
  start_safe _ h := absurd (enc_inj h) (by simp)

/-- **At most `d` agents fail on `G_d`** ([Bhattacharya2025Perpetual] Thm 66 p. 57) if the hole is
active in every round: for every protocol some port labelling leaves a leaf that is not visited
infinitely often. -/
theorem agents_fail {d k : ℕ} (hd : 4 ≤ d) (hkd : k ≤ d) (P : Proto) (hk : HoleKind) (ha : HoleAdv)
    (hact : ∀ t, (En hd P hk ha k fun _ => 1).active t = true) :
    ∃ σ : Lab d, ¬ ∀ v, Reach (gr hd σ) (enc .v) (enc (.u ⟨0, by omega⟩)) v →
      VisitedIO (Rn hd P hk ha k σ) ∅ v := by
  obtain ⟨σ, hσ⟩ := exists_labelling hact
  refine ⟨σ, fun hS => ?_⟩
  have hD : ∀ i, ∃ s a, Die k hd P hk ha σ s i a := by
    intro i
    obtain ⟨t, -, a, -, h1, h2⟩ := hS _ (reach_w hd σ i) 0
    exact hσ i ⟨t, a, h1, dec_eq.2 h2⟩
  choose s a hsa using hD
  have dead : ∀ i t, s i < t → (Rn hd P hk ha k σ t).alive (a i) ≠ true := by
    intro i t ht hal
    exact ((alive_succ hact σ (s i) (a i)).1 (alive_mono hact σ (a i) ht hal)).2 (hsa i).2.2
  have inj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy (s i) (s j) with h | h | h
    · exact absurd (hsa j).1 (hij ▸ dead i _ h)
    · have h1 := (hsa i).2.1
      rw [h, hij, (hsa j).2.1] at h1
      simpa using h1.symm
    · exact absurd (hsa i).1 (hij ▸ dead j _ h)
  have hcard : d ≤ k := by simpa using Fintype.card_le_of_injective a inj
  have hsurj : Function.Surjective a :=
    ((Fintype.bijective_iff_injective_and_card a).2 ⟨inj, by simp; omega⟩).2
  obtain ⟨t, ht, b, -, h1, -⟩ :=
    hS _ (reach_w hd σ ⟨0, by omega⟩) (Finset.univ.sup s + 1)
  obtain ⟨i, rfl⟩ := hsurj b
  have : s i ≤ Finset.univ.sup s := Finset.le_sup (Finset.mem_univ i)
  exact dead i t (by omega) h1

/-- **The survey's row for a black hole** ([Bhattacharya2025Perpetual] Thm 66 p. 57): `d` agents do
not explore all graphs of maximum degree at most `d`, for every `d ≥ 4`. -/
theorem graph_black_hole_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2025Perpetual_graph_black_hole_0_at_model := by
  intro d hd
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ d := ha w
  obtain ⟨σ, hno⟩ := agents_fail hd hk (alg : GHAlgo).P .blackHole holeIdle fun _ => rfl
  have hfit : Fits axes_graph_black_hole (inst hd (alg : GHAlgo).k σ) :=
    ⟨trivial, fun _ => rfl, fun _ _ => rfl⟩
  refine hno (solves_iff.1 (hall ⟨_, hfit⟩ (admits_iff.2 ⟨rfl, ?_, ?_⟩) ?_) holeIdle ∅ advIdle
    (by simp))
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · show (Finset.univ.sup fun x : Fin (2 * d + 1) => deg (dec x)) ≤ d
    exact Finset.sup_le fun x _ => deg_le hd (dec x)

/-- **The survey's row for a gray hole** ([Bhattacharya2025Perpetual] Thm 66 p. 57): the same bound,
with the schedule that activates the hole in every round. -/
theorem graph_home_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2025Perpetual_graph_home_1_at_model := by
  intro d hd
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ d := ha w
  let on : HoleAdv := ⟨fun _ => true, fun _ => true⟩
  obtain ⟨σ, hno⟩ := agents_fail hd hk (alg : GHAlgo).P .byzantine on fun _ => rfl
  have hfit : Fits axes_graph_home (inst hd (alg : GHAlgo).k σ) :=
    ⟨trivial, fun _ => rfl, fun _ _ => rfl⟩
  refine hno (solves_iff.1 (hall ⟨_, hfit⟩ (admits_iff.2 ⟨rfl, ?_, ?_⟩) ?_) on ∅ advIdle
    (by simp))
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)
  · show (Finset.univ.sup fun x : Fin (2 * d + 1) => deg (dec x)) ≤ d
    exact Finset.sup_le fun x _ => deg_le hd (dec x)

end MobilityMatters.Survey.GrayHoleExploration.Rows.GraphDegreeLower
