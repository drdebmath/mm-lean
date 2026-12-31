module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Walks on an oriented square grid (hub task 6076)

`NG V` is a port-labelled graph with the ports as numbers; `Chart G N F φ` says that
`φ` gives the coordinates of a square grid of side `N + 1` and that the table `F` names, at a node
of degree four, the port opposite to the entry port.  `Chart0` is the grid without the table.

* The boundary walk `pr G false` leaves a boundary node by the other port that leads to a node of
  degree less than four; from any boundary node it goes around the grid in `4 N` steps.
* The step `gF G F` follows the table; with the right table it goes along a straight line.
* The right table is not known to the agents.  `dv` runs through all `nT` tables with doubling
  windows, so a search along `dv` leaves the interior within `4 nT (N + 1)` steps.

| Source | Lean name | Status |
|---|---|---|
| none (own lemma): the boundary walk is a lap | `bd_step`, `bd_lap`, `lap_pos`, `lap_end` | PROVED |
| none (own lemma): from any boundary node to any corner | `bd_start`, `home` | PROVED |
| none (own lemma): the search reaches the boundary | `dv_window`, `search_hits` | PROVED |
| none (own lemma): a table is right on a column iff the walk ends opposite | `column_back`, `column_true` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridWalk

section

/-- A port graph whose ports are natural numbers; an invalid port is a loop. -/
structure NG (V : Type*) where
  deg : V → ℕ
  nb : V → ℕ → V
  rv : V → ℕ → ℕ
  inj : ∀ v p q, p < deg v → q < deg v → nb v p = nb v q → p = q
  rval : ∀ v p, p < deg v → rv v p < deg (nb v p)
  rsp : ∀ v p, p < deg v → nb (nb v p) (rv v p) = v
  out : ∀ v p, deg v ≤ p → nb v p = v ∧ rv v p = p

/-- Two points of the integer grid at distance one. -/
def Stp (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨ (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

/-- A table for the straight-through port at a node of degree four. -/
abbrev Tab := Fin 4 → Fin 4 → Fin 4

/-- The port a table gives for the entry port `q` and its reverse port `r`. -/
def app (F : Tab) (q r : ℕ) : ℕ := (F (Fin.ofNat 4 q) (Fin.ofNat 4 r)).val

/-- A table names a port below four. -/
theorem app_lt (F : Tab) (q r : ℕ) : app F q r < 4 := (F _ _).isLt

variable {V : Type*}

/-- Coordinates of a square grid of side `N + 1`. -/
structure Chart0 (G : NG V) (N : ℕ) (φ : V → ℕ × ℕ) : Prop where
  le : ∀ v, (φ v).1 ≤ N ∧ (φ v).2 ≤ N
  inj : Function.Injective φ
  surj : ∀ a b, a ≤ N → b ≤ N → ∃ v, φ v = (a, b)
  adj : ∀ v u, (∃ p, p < G.deg v ∧ G.nb v p = u) ↔ Stp (φ v) (φ u)

/-- Coordinates of a square grid of side `N + 1`, with the straight table `F`. -/
structure Chart (G : NG V) (N : ℕ) (F : Tab) (φ : V → ℕ × ℕ) : Prop extends Chart0 G N φ where
  str : ∀ v q, G.deg v = 4 → q < 4 →
    (φ (G.nb v q)).1 + (φ (G.nb v (app F q (G.rv v q)))).1 = 2 * (φ v).1 ∧
    (φ (G.nb v q)).2 + (φ (G.nb v (app F q (G.rv v q)))).2 = 2 * (φ v).2

/-- Exchange the two coordinates. -/
def swp (φ : V → ℕ × ℕ) : V → ℕ × ℕ := fun v => ((φ v).2, (φ v).1)

/-- Quarter turn of the coordinates. -/
def trn (N : ℕ) (φ : V → ℕ × ℕ) : V → ℕ × ℕ := fun v => ((φ v).2, N - (φ v).1)

section chart
variable {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- Coordinates stay coordinates when the two axes are exchanged. -/
theorem Chart.swp (h : Chart G N F φ) : Chart G N F (swp φ) where
  le v := ⟨(h.le v).2, (h.le v).1⟩
  inj a b hab := h.inj (Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab))
  surj a b ha hb := by
    obtain ⟨v, hv⟩ := h.surj b a hb ha
    exact ⟨v, by simp [CrashGridWalk.swp, hv]⟩
  adj v u := by
    rw [h.adj]; unfold Stp CrashGridWalk.swp; tauto
  str v q hd hq := ⟨(h.str v q hd hq).2, (h.str v q hd hq).1⟩

/-- Coordinates stay coordinates after a quarter turn. -/
theorem Chart.trn (h : Chart G N F φ) : Chart G N F (trn N φ) where
  le v := ⟨(h.le v).2, Nat.sub_le _ _⟩
  inj a b hab := by
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    have := h.le a; have := h.le b
    simp only [CrashGridWalk.trn] at h1 h2
    exact h.inj (Prod.ext (by omega) h1)
  surj a b ha hb := by
    obtain ⟨v, hv⟩ := h.surj (N - b) a (by omega) ha
    exact ⟨v, by simp only [CrashGridWalk.trn, hv]; ext <;> simp; omega⟩
  adj v u := by
    have := h.le u; have := h.le v
    rw [h.adj]; unfold Stp CrashGridWalk.trn; simp only; omega
  str v q hd hq := by
    have := h.str v q hd hq
    have := h.le v; have := h.le (G.nb v q); have := h.le (G.nb v (app F q (G.rv v q)))
    simp only [CrashGridWalk.trn]; omega

/-- Coordinates stay coordinates after `j` quarter turns. -/
theorem Chart.trnI (h : Chart G N F φ) (j : ℕ) : Chart G N F ((CrashGridWalk.trn N)^[j] φ) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trn

/-- The degree of a node from its coordinates. -/
theorem Chart0.deg_eq (h : Chart0 G N φ) (v : V) :
    G.deg v = (if (φ v).1 < N then 1 else 0) + (if 0 < (φ v).1 then 1 else 0) +
      (if (φ v).2 < N then 1 else 0) + (if 0 < (φ v).2 then 1 else 0) := by
  classical
  rcases hv : φ v with ⟨x, y⟩
  have hle := h.le v
  rw [hv] at hle
  simp only at hle ⊢
  have hc : ((Finset.range (G.deg v)).image fun p => φ (G.nb v p)).card = G.deg v := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro p hp q hq hpq
    exact G.inj v p q (by simpa using hp) (by simpa using hq) (h.inj hpq)
  have hi : ((Finset.range (G.deg v)).image fun p => φ (G.nb v p)) =
      (if x < N then {(x + 1, y)} else ∅) ∪ (if 0 < x then {(x - 1, y)} else ∅) ∪
      (if y < N then {(x, y + 1)} else ∅) ∪ (if 0 < y then {(x, y - 1)} else ∅) := by
    ext ⟨a, b⟩
    have key : (∃ p, p < G.deg v ∧ φ (G.nb v p) = (a, b)) ↔
        (a ≤ N ∧ b ≤ N ∧ Stp (x, y) (a, b)) := by
      constructor
      · rintro ⟨p, hp, hpe⟩
        have h1 := (h.adj v (G.nb v p)).1 ⟨p, hp, rfl⟩
        have h2 := h.le (G.nb v p)
        rw [hpe] at h1 h2; rw [hv] at h1
        exact ⟨h2.1, h2.2, h1⟩
      · rintro ⟨ha, hb, hs⟩
        obtain ⟨u, hu⟩ := h.surj a b ha hb
        obtain ⟨p, hp, hpe⟩ := (h.adj v u).2 (by rw [hv, hu]; exact hs)
        exact ⟨p, hp, by rw [hpe, hu]⟩
    simp only [Finset.mem_image, Finset.mem_range, key, Finset.mem_union]
    unfold Stp
    split_ifs <;> simp <;> omega
  rw [← hc, hi]
  split_ifs <;> simp only [Finset.empty_union, Finset.union_empty,
    Finset.singleton_union, Finset.insert_union, Finset.card_empty]
  all_goals first
    | rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    | rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    | rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    | rw [Finset.card_singleton]
  all_goals simp
  all_goals omega

end chart

end

section

variable {V : Type*}

/-! ## The moves -/

/-- The first port probed at a boundary node entered by `q`. -/
def P1 (q : ℕ) : ℕ := if q = 0 then 1 else 0
/-- The second port probed at a boundary node entered by `q`. -/
def P2 (q : ℕ) : ℕ := if q ≤ 1 then 2 else 1

/-- Leave by the port `p`; the second component is the entry port. -/
def go (G : NG V) (p : ℕ) (z : V × ℕ) : V × ℕ := (G.nb z.1 p, G.rv z.1 p)

/-- The probe: take the first other port, and the second one if the degree test fails. -/
def pr (G : NG V) (b : Bool) (z : V × ℕ) : V × ℕ :=
  if decide (G.deg (G.nb z.1 (P1 z.2)) = 4) = b then go G (P1 z.2) z else go G (P2 z.2) z

/-- One step along the table `F` at an interior node; no move elsewhere. -/
def gF (G : NG V) (F : Tab) (z : V × ℕ) : V × ℕ :=
  if G.deg z.1 = 4 then go G (app F z.2 (G.rv z.1 z.2)) z else z

section
variable {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-- After a move the entry port is a port of the new node. -/
theorem go_valid {p : ℕ} {z : V × ℕ} (h : p < G.deg z.1) :
    (go G p z).2 < G.deg (go G p z).1 := G.rval _ _ h

/-- A step along a table keeps the entry port valid. -/
theorem gF_valid {F : Tab} {z : V × ℕ} (h : z.2 < G.deg z.1) :
    (gF G F z).2 < G.deg (gF G F z).1 := by
  unfold gF
  split_ifs with h4
  · exact go_valid (by rw [h4]; exact app_lt _ _ _)
  · exact h

/-- The port that leads to given coordinates. -/
theorem Chart.port (h : Chart G N F φ) {v : V} {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hs : Stp (φ v) (a, b)) : ∃ p, p < G.deg v ∧ φ (G.nb v p) = (a, b) := by
  obtain ⟨u, hu⟩ := h.surj a b ha hb
  obtain ⟨p, hp, hpe⟩ := (h.adj v u).2 (by rw [hu]; exact hs)
  exact ⟨p, hp, by rw [hpe, hu]⟩

/-- The neighbour through a port is at distance one in the coordinates. -/
theorem Chart.stp (h : Chart G N F φ) {v : V} {p : ℕ} (hp : p < G.deg v) :
    Stp (φ v) (φ (G.nb v p)) := (h.adj v _).1 ⟨p, hp, rfl⟩

/-- The walk along the boundary: the agent is at `(x, 0)`, having come from `(x - 1, 0)`, or
from `(0, 1)` at the corner. -/
def Bd (G : NG V) (φ : V → ℕ × ℕ) (x : ℕ) (z : V × ℕ) : Prop :=
  φ z.1 = (x, 0) ∧ z.2 < G.deg z.1 ∧ φ (G.nb z.1 z.2) = if x = 0 then (0, 1) else (x - 1, 0)

/-- Leaving to a port with known target. -/
theorem go_back (_h : Chart G N F φ) {v : V} {p q : ℕ} (hp : p < G.deg v) :
    (go G p (v, q)).2 < G.deg (go G p (v, q)).1 ∧
      φ (G.nb (go G p (v, q)).1 (go G p (v, q)).2) = φ v :=
  ⟨G.rval _ _ hp, congrArg φ (G.rsp _ _ hp)⟩

/-- The probe from the boundary, in general: with the entry port `q` valid, a neighbour `u`
that passes the test, and no other port that passes it, the probe goes to `u`. -/
theorem pr_target {b : Bool} {v : V} {q p : ℕ} (hd : G.deg v ≤ 3) (hq : q < G.deg v)
    (hp : p < G.deg v) (hpq : p ≠ q) (ht : decide (G.deg (G.nb v p) = 4) = b)
    (ho : ∀ p', p' < G.deg v → p' ≠ q → p' ≠ p → decide (G.deg (G.nb v p') = 4) ≠ b) :
    pr G b (v, q) = go G p (v, q) := by
  unfold pr
  simp only
  by_cases h1 : p = P1 q
  · subst h1; rw [ite_eq_left ht]
  · have hP1 : P1 q < G.deg v ∧ P1 q ≠ q := by unfold P1 at h1 ⊢; split_ifs at h1 ⊢ <;> omega
    rw [ite_eq_right (ho _ hP1.1 hP1.2 (Ne.symm h1))]
    have : P2 q = p := by unfold P1 at h1; unfold P2; split_ifs at h1 ⊢ <;> omega
    rw [this]

/-- **One boundary step.** -/
theorem bd_step (h : Chart G N F φ) {x : ℕ} {z : V × ℕ} (hz : Bd G φ x z) (hx : x < N) :
    Bd G φ (x + 1) (pr G false z) := by
  obtain ⟨v, q⟩ := z
  obtain ⟨h1, h2, h3⟩ := hz
  simp only at h1 h2 h3
  have hd := h.deg_eq v
  rw [h1] at hd
  obtain ⟨p, hp, hpe⟩ := h.port (v := v) (a := x + 1) (b := 0) (by omega) (by omega)
    (by rw [h1]; unfold Stp; simp)
  have hpq : p ≠ q := by
    rintro rfl; rw [hpe] at h3; split_ifs at h3 <;> simp at h3; omega
  have hdu := h.deg_eq (G.nb v p)
  rw [hpe] at hdu
  have := pr_target (G := G) (b := false) (v := v) (q := q) (p := p)
    (by rw [hd]; simp only; split_ifs <;> omega) h2 hp hpq
    (by rw [hdu]; simp only [decide_eq_false_iff_not]; split_ifs <;> omega) (by
      intro p' hp' hq' hpp'
      have hs := h.stp hp'
      have hn1 : φ (G.nb v p') ≠ φ (G.nb v p) := fun e => hpp' (G.inj _ _ _ hp' hp (h.inj e))
      have hn2 : φ (G.nb v p') ≠ φ (G.nb v q) := fun e => hq' (G.inj _ _ _ hp' h2 (h.inj e))
      have hle := h.le (G.nb v p')
      have hdu' := h.deg_eq (G.nb v p')
      rcases hc : φ (G.nb v p') with ⟨a, b⟩
      rw [hc] at hs hn1 hn2 hle hdu'
      rw [h1] at hs; rw [hpe] at hn1; rw [h3] at hn2
      unfold Stp at hs
      simp only [ne_eq, Prod.mk.injEq] at hs hn1 hle hdu'
      have : a = x ∧ b = 1 ∧ 0 < x := by
        split_ifs at hn2 <;> simp only [ne_eq, Prod.mk.injEq] at hn2 <;> omega
      obtain ⟨rfl, rfl, h0⟩ := this
      simp only [ne_eq, decide_eq_false_iff_not, not_not]
      rw [hdu']; split_ifs <;> omega)
  rw [this]
  have hb := go_back h (q := q) hp
  exact ⟨hpe, hb.1, by rw [hb.2, h1]; simp⟩

/-- **The inward step** from a side node that is no corner. -/
theorem in_step (h : Chart G N F φ) {x : ℕ} {z : V × ℕ} (hz : Bd G φ x z) (h0 : 0 < x)
    (hx : x < N) : φ (pr G true z).1 = (x, 1) ∧ (pr G true z).2 < G.deg (pr G true z).1 ∧
      φ (G.nb (pr G true z).1 (pr G true z).2) = (x, 0) := by
  obtain ⟨v, q⟩ := z
  obtain ⟨h1, h2, h3⟩ := hz
  simp only at h1 h2 h3
  have hd := h.deg_eq v
  rw [h1] at hd
  obtain ⟨p, hp, hpe⟩ := h.port (v := v) (a := x) (b := 1) (by omega) (by omega)
    (by rw [h1]; unfold Stp; simp)
  have hpq : p ≠ q := by
    rintro rfl; rw [hpe] at h3; split_ifs at h3 <;> simp at h3; omega
  have hdu := h.deg_eq (G.nb v p)
  rw [hpe] at hdu
  have := pr_target (G := G) (b := true) (v := v) (q := q) (p := p)
    (by rw [hd]; simp only; split_ifs <;> omega) h2 hp hpq
    (by rw [hdu]; simp only [decide_eq_true_eq]; split_ifs <;> omega) (by
      intro p' hp' hq' hpp'
      have hs := h.stp hp'
      have hn1 : φ (G.nb v p') ≠ φ (G.nb v p) := fun e => hpp' (G.inj _ _ _ hp' hp (h.inj e))
      have hdu' := h.deg_eq (G.nb v p')
      rcases hc : φ (G.nb v p') with ⟨a, b⟩
      rw [hc] at hs hn1 hdu'
      rw [h1] at hs; rw [hpe] at hn1
      unfold Stp at hs
      simp only [ne_eq, Prod.mk.injEq] at hs hn1 hdu'
      have : b = 0 := by omega
      subst this
      simp only [ne_eq, decide_eq_true_eq]
      rw [hdu']; split_ifs <;> omega)
  rw [this]
  have hb := go_back h (q := q) hp
  exact ⟨hpe, hb.1, by rw [hb.2, h1]⟩

/-- At the end of a side the boundary walk is at the start of the next side. -/
theorem bd_turn {z : V × ℕ} (hN : 1 ≤ N) (hz : Bd G φ N z) : Bd G (trn N φ) 0 z := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨by simp [trn, h1], h2, ?_⟩
  rw [ite_eq_right (by omega)] at h3
  simp only [trn, h3, ite_true, Prod.mk.injEq, true_and]; omega

/-- `r` steps of the boundary walk along one side. -/
theorem bd_iter (h : Chart G N F φ) {x : ℕ} {z : V × ℕ} (hz : Bd G φ x z) (r : ℕ)
    (hr : x + r ≤ N) : Bd G φ (x + r) ((pr G false)^[r] z) := by
  induction r with
  | zero => exact hz
  | succ r ih =>
    have h1 : x + r < N := by omega
    rw [Function.iterate_succ_apply']; exact bd_step h (ih h1.le) h1

/-- `j` whole sides of the boundary walk. -/
theorem bd_side (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} (hz : Bd G φ 0 z) (j : ℕ) :
    Bd G ((trn N)^[j] φ) 0 ((pr G false)^[j * N] z) := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    have := bd_turn hN (by simpa using bd_iter (h.trnI j) ih N (by omega))
    rw [Function.iterate_succ_apply', Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    exact this

/-- The boundary walk after `j` sides and `r` further steps. -/
theorem bd_lap (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} (hz : Bd G φ 0 z) (j r : ℕ)
    (hr : r ≤ N) : Bd G ((trn N)^[j] φ) r ((pr G false)^[j * N + r] z) := by
  have := bd_iter (h.trnI j) (bd_side h hN hz j) r (by omega)
  rw [Nat.add_comm (j * N), Function.iterate_add_apply]
  simpa using this

/-- The point of the boundary after `i` steps from the corner `(0, 0)`. -/
def bpos (N i : ℕ) : ℕ × ℕ :=
  if i < N then (i, 0) else if i < 2 * N then (N, i - N)
  else if i < 3 * N then (3 * N - i, N) else (0, 4 * N - i)

/-- The place on the lap of a point given in the turned coordinates. -/
theorem trn_pos (h : Chart G N F φ) {v : V} {j r : ℕ} (hj : j < 4) (hr : r < N)
    (hv : (trn N)^[j] φ v = (r, 0)) : φ v = bpos N (j * N + r) := by
  have hle := h.le v
  rcases hw : φ v with ⟨a, b⟩
  rw [hw] at hle
  unfold bpos
  interval_cases j <;> simp only [Function.iterate_succ, Function.iterate_zero, Function.comp,
    id, trn, hw, Prod.mk.injEq] at hv hle ⊢ <;>
    split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; omega)

/-- The position after `i` steps of the lap from `(0, 0)`. -/
theorem lap_pos (h : Chart G N F φ) {z : V × ℕ} (hz : Bd G φ 0 z) {i : ℕ}
    (hi : i < 4 * N) : φ ((pr G false)^[i] z).1 = bpos N i := by
  have hN : 0 < N := by omega
  have hj : i / N < 4 := (Nat.div_lt_iff_lt_mul hN).2 hi
  have hr := Nat.mod_lt i hN
  have := bd_lap h hN hz (i / N) (i % N) hr.le
  have e : i / N * N + i % N = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i N
  rw [e] at this
  rw [trn_pos h hj hr this.1, e]

/-- Four quarter turns are the identity. -/
theorem trn4 (h : Chart G N F φ) : (trn N)^[4] φ = φ := by
  funext v
  have := h.le v
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, trn]
  ext <;> simp only <;> omega

/-- After `4 N` steps the lap is closed. -/
theorem lap_end (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} (hz : Bd G φ 0 z) :
    Bd G φ 0 ((pr G false)^[4 * N] z) := by
  have := bd_side h hN hz 4
  rwa [trn4 h] at this

end

end

section

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-! ## From any boundary node -/

/-- A node of degree other than four lies on one of the four sides. -/
theorem side_exists (h : Chart G N F φ) (hN : 1 ≤ N) {v : V} (hd : G.deg v ≠ 4) :
    ∃ j < 4, ∃ x < N, (trn N)^[j] φ v = (x, 0) := by
  have hle := h.le v
  have hd' := h.deg_eq v
  rcases hw : φ v with ⟨a, b⟩
  rw [hw] at hle hd'
  simp only at hle hd'
  have hb : a = 0 ∨ a = N ∨ b = 0 ∨ b = N := by
    by_contra hc
    apply hd; rw [hd']; split_ifs <;> omega
  by_cases h1 : b = 0 ∧ a < N
  · exact ⟨0, by omega, a, h1.2, by simp [hw, h1.1]⟩
  by_cases h2 : a = N ∧ b < N
  · exact ⟨1, by omega, b, h2.2, by simp [trn, hw, h2.1]⟩
  by_cases h3 : b = N ∧ 0 < a
  · exact ⟨2, by omega, N - a, by omega, by simp [trn, hw, h3.1]⟩
  · exact ⟨3, by omega, N - b, by omega, by simp [trn, hw]; omega⟩

/-- Exchanging the axes after `j` quarter turns is some number of quarter turns of the exchanged
axes. -/
theorem swp_trn (h : Chart G N F φ) {j : ℕ} (hj : j ≤ 4) :
    ∃ i < 4, swp ((trn N)^[j] φ) = (trn N)^[i] (swp φ) := by
  have key : ∀ i, (∀ v, swp ((trn N)^[j] φ) v = (trn N)^[i] (swp φ) v) →
      swp ((trn N)^[j] φ) = (trn N)^[i] (swp φ) := fun i hi => funext hi
  interval_cases j
  · exact ⟨0, by omega, rfl⟩
  · refine ⟨3, by omega, key _ fun v => ?_⟩
    have := h.le v
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, trn, swp]
    ext <;> simp only; omega
  · refine ⟨2, by omega, key _ fun v => ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, trn, swp]
  · refine ⟨1, by omega, key _ fun v => ?_⟩
    have := h.le v
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, trn, swp]
    ext <;> simp only; omega
  · exact ⟨0, by omega, by rw [trn4 h]; rfl⟩

/-- The probe goes to a boundary neighbour, whatever the entry port. -/
theorem pr_boundary (h : Chart G N F φ) (hN : 1 ≤ N) {v : V} {q x : ℕ}
    (hv : φ v = (x, 0)) :
    ∃ p < G.deg v, pr G false (v, q) = go G p (v, q) ∧ G.deg (G.nb v p) ≠ 4 := by
  have hle := h.le v
  have hd := h.deg_eq v
  rw [hv] at hd hle
  simp only at hd hle
  have hP1 : P1 q < G.deg v := by unfold P1; rw [hd]; split_ifs <;> omega
  have h4 : ∀ p < G.deg v, G.deg (G.nb v p) = 4 → φ (G.nb v p) = (x, 1) ∧ G.deg v = 3 := by
    intro p hp h4
    have hs := h.stp hp
    have hdu := h.deg_eq (G.nb v p)
    rcases hc : φ (G.nb v p) with ⟨a, b⟩
    rw [hc, hv] at hs; rw [hc, h4] at hdu
    unfold Stp at hs
    simp only at hs hdu
    have : 0 < b ∧ 0 < a ∧ a < N := by split_ifs at hdu <;> omega
    refine ⟨by ext <;> simp only <;> omega, ?_⟩
    rw [hd]; split_ifs <;> omega
  by_cases ht : G.deg (G.nb v (P1 q)) = 4
  · obtain ⟨h5, h6⟩ := h4 _ hP1 ht
    have hP2 : P2 q < G.deg v := by unfold P2; rw [h6]; split_ifs <;> omega
    refine ⟨P2 q, hP2, by simp [pr, ht], fun h7 => ?_⟩
    have := G.inj v _ _ hP1 hP2 (h.inj (h5.trans (h4 _ hP2 h7).1.symm))
    unfold P1 P2 at this; split_ifs at this <;> omega
  · exact ⟨P1 q, hP1, by simp [pr, ht], ht⟩

/-- **From any boundary node, one probe puts the agent on a lap** in one of the two directions. -/
theorem bd_start (h : Chart G N F φ) (hN : 1 ≤ N) {v : V} {q : ℕ} (hd : G.deg v ≠ 4) :
    ∃ χ, (χ = φ ∨ χ = swp φ) ∧ ∃ j < 4, ∃ x < N, (trn N)^[j] χ v = (x, 0) ∧
      Bd G ((trn N)^[j] χ) (x + 1) (pr G false (v, q)) := by
  obtain ⟨j, hj, x, hx, hv⟩ := side_exists h hN hd
  have hψ := h.trnI j
  obtain ⟨p, hp, hpr, h4⟩ := pr_boundary hψ hN (q := q) hv
  have hb := G.rval v p hp
  have hr := G.rsp v p hp
  have hs := hψ.stp hp
  have hdu := hψ.deg_eq (G.nb v p)
  have hle := hψ.le (G.nb v p)
  rcases hc : (trn N)^[j] φ (G.nb v p) with ⟨a, b⟩
  rw [hc] at hs hdu hle; rw [hv] at hs
  unfold Stp at hs
  simp only at hs hdu hle
  have hcase : (a = x + 1 ∧ b = 0) ∨ (0 < x ∧ a = x - 1 ∧ b = 0) ∨ (x = 0 ∧ a = 0 ∧ b = 1) := by
    by_contra hcon
    have h5 : a = x ∧ b = 1 ∧ 0 < x := by omega
    apply h4; rw [hdu]; split_ifs <;> omega
  rw [hpr]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨h0, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨φ, Or.inl rfl, j, hj, x, hx, hv, hc, hb, by simp [go, hr, hv]⟩
  · obtain ⟨i, hi, he⟩ := swp_trn h (j := j + 1) (by omega)
    rw [Function.iterate_succ_apply'] at he
    refine ⟨swp φ, Or.inr rfl, i, hi, N - x, by omega, ?_, ?_, hb, ?_⟩
    · rw [← he]; simp [swp, trn, hv]
    · rw [← he]; simp only [swp, trn, go, hc]; ext <;> simp only; omega
    · rw [← he]; simp [swp, trn, go, hr, hv]
  · obtain ⟨i, hi, he⟩ := swp_trn h (j := j) (by omega)
    refine ⟨swp φ, Or.inr rfl, i, hi, 0, by omega, ?_, ?_, hb, ?_⟩
    · rw [← he]; simp [swp, hv]
    · rw [← he]; simp [swp, go, hc]
    · rw [← he]; simp [swp, go, hr, hv]

/-- A lap from the middle of a side. -/
theorem bd_mid (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} {j r : ℕ} (hr : r ≤ N)
    (hz : Bd G ((trn N)^[j] φ) r z) (l : ℕ) : ∃ j' r', r' ≤ N ∧ j' * N + r' = j * N + r + l ∧
      Bd G ((trn N)^[j'] φ) r' ((pr G false)^[l] z) := by
  induction l with
  | zero => exact ⟨j, r, hr, rfl, hz⟩
  | succ l ih =>
    obtain ⟨j', r', h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases Nat.lt_or_ge r' N with h4 | h4
    · exact ⟨j', r' + 1, h4, by omega, bd_step (h.trnI j') h3 h4⟩
    · obtain rfl : r' = N := by omega
      have h5 := bd_turn hN h3
      rw [← Function.iterate_succ_apply' (trn r')] at h5
      exact ⟨j' + 1, 1, hN, by rw [Nat.succ_mul]; omega, bd_step (h.trnI _) h5 hN⟩

/-- The position on a boundary walk that starts in the middle of a side. -/
theorem bd_mid_pos (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} {j r : ℕ} (hr : r ≤ N)
    (hz : Bd G ((trn N)^[j] φ) r z) {l : ℕ} (hl : j * N + r + l < 4 * N) :
    φ ((pr G false)^[l] z).1 = bpos N (j * N + r + l) := by
  obtain ⟨j', r', h1, h2, h3⟩ := bd_mid h hN hr hz l
  rw [← h2] at hl ⊢
  rcases Nat.lt_or_ge r' N with h4 | h4
  · exact trn_pos h (Nat.lt_of_mul_lt_mul_right (a := N) (by omega)) h4 h3.1
  · obtain rfl : r' = N := by omega
    have h5 := bd_turn hN h3
    rw [← Function.iterate_succ_apply' (trn r')] at h5
    have e : j' * r' + r' = (j' + 1) * r' + 0 := by rw [Nat.succ_mul]; rfl
    rw [e] at hl ⊢
    exact trn_pos h (Nat.lt_of_mul_lt_mul_right (a := r') (by omega)) hN h5.1

/-- A boundary walk that starts in the middle of a side reaches `(0, 0)`. -/
theorem bd_mid_end (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} {j r : ℕ} (hr : r ≤ N)
    (hz : Bd G ((trn N)^[j] φ) r z) {l : ℕ} (hl : j * N + r + l = 4 * N) :
    Bd G φ 0 ((pr G false)^[l] z) := by
  obtain ⟨j', r', h1, h2, h3⟩ := bd_mid h hN hr hz l
  rw [hl] at h2
  rcases Nat.lt_or_ge r' N with h4 | h4
  · have h6 : j' < 5 := Nat.lt_of_mul_lt_mul_right (a := N) (by omega)
    have h7 : 3 < j' := by
      by_contra h8
      have := Nat.mul_le_mul_right N (show j' ≤ 3 by omega)
      omega
    obtain rfl : j' = 4 := by omega
    obtain rfl : r' = 0 := by omega
    rwa [trn4 h] at h3
  · obtain rfl : r' = N := by omega
    have h5 := bd_turn hN h3
    rw [← Function.iterate_succ_apply' (trn r')] at h5
    have h6 : (j' + 1) * r' = 4 * r' := by rw [Nat.succ_mul]; exact h2
    have h7 := Nat.eq_of_mul_eq_mul_right (show 0 < r' by omega) h6
    obtain rfl : j' = 3 := by omega
    have h8 : Bd G ((trn r')^[4] φ) 0 ((pr G false)^[l] z) := h5
    rwa [trn4 h] at h8

/-- Inside the lap the walk is not at `(0, 0)`. -/
theorem bpos_ne {i : ℕ} (h0 : 0 < i) (hi : i < 4 * N) : bpos N i ≠ (0, 0) := by
  unfold bpos; split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- **The way home**: from a boundary node other than the corner `c = (0, 0)`, the probes reach
`c` after `4 N - i` steps for the first time, where `i` is the place of the node on the lap from
`c` in the direction the agent walks. -/
theorem home (h : Chart G N F φ) (hN : 1 ≤ N) {z : V × ℕ} {c : V} (hd : G.deg z.1 ≠ 4)
    (hc : φ c = (0, 0)) (hz : z.1 ≠ c) :
    ∃ χ, (χ = φ ∨ χ = swp φ) ∧ ∃ i, 0 < i ∧ i < 4 * N ∧ χ z.1 = bpos N i ∧
      (∀ l < 4 * N - i, ((pr G false)^[l] z).1 ≠ c ∧ G.deg ((pr G false)^[l] z).1 ≠ 4) ∧
      ((pr G false)^[4 * N - i] z).1 = c ∧ Bd G χ 0 ((pr G false)^[4 * N - i] z) := by
  obtain ⟨χ, hχ, j, hj, x, hx, hv, hb⟩ := bd_start h hN (q := z.2) hd
  have hC : Chart G N F χ := by rcases hχ with rfl | rfl; exacts [h, h.swp]
  have hc' : χ c = (0, 0) := by rcases hχ with rfl | rfl; exacts [hc, by simp [swp, hc]]
  have hjN : j * N + x < 4 * N := by
    have := Nat.mul_le_mul_right N (show j ≤ 3 by omega); omega
  have hp := trn_pos hC hj hx hv
  have hi : 0 < j * N + x := by
    rcases Nat.eq_zero_or_pos (j * N + x) with h0 | h0
    · rw [h0] at hp
      exact absurd (hC.inj (hp.trans (by rw [hc']; unfold bpos; rw [ite_eq_left (by omega)]))) hz
    · exact h0
  have hdeg : ∀ k ψ r (y : V × ℕ), Chart G N F ψ → Bd G ((trn N)^[k] ψ) r y → G.deg y.1 ≠ 4 := by
    intro k ψ r y hψ hy
    have := (hψ.trnI k).deg_eq y.1
    rw [hy.1] at this; rw [this]; simp only; split_ifs <;> omega
  refine ⟨χ, hχ, j * N + x, hi, hjN, hp, ?_, ?_⟩
  · intro l hl
    rcases l with _ | l
    · exact ⟨hz, hd⟩
    · rw [Function.iterate_succ_apply]
      constructor
      · intro he
        have h1 := bd_mid_pos hC hN hx hb (l := l) (by omega)
        rw [he, hc'] at h1
        exact bpos_ne (by omega) (by omega) h1.symm
      · obtain ⟨j', r', -, -, h3⟩ := bd_mid hC hN hx hb l
        exact hdeg _ _ _ _ hC h3
  · obtain ⟨l, hl⟩ : ∃ l, 4 * N - (j * N + x) = l + 1 := ⟨4 * N - (j * N + x) - 1, by omega⟩
    rw [hl, Function.iterate_succ_apply]
    have h1 := bd_mid_end hC hN hx hb (l := l) (by omega)
    exact ⟨hC.inj (h1.1.trans hc'.symm), h1⟩

end

section

variable {V : Type*} {G : NG V} {N : ℕ} {F : Tab} {φ : V → ℕ × ℕ}

/-! ## Straight lines -/

/-- The agent moves in the direction of the first coordinate. -/
def Ln (G : NG V) (χ : V → ℕ × ℕ) (x y : ℕ) (z : V × ℕ) : Prop :=
  χ z.1 = (x, y) ∧ z.2 < G.deg z.1 ∧ 1 ≤ x ∧ χ (G.nb z.1 z.2) = (x - 1, y)

/-- A node and an entry port lie on a line of some coordinates. -/
theorem line_exists (h : Chart G N F φ) {z : V × ℕ} (hq : z.2 < G.deg z.1) :
    ∃ χ, Chart G N F χ ∧ ∃ x y, Ln G χ x y z := by
  have hs := h.stp hq
  have h1 := h.le z.1
  have h2 := h.le (G.nb z.1 z.2)
  rcases hv : φ z.1 with ⟨a, b⟩
  rcases hu : φ (G.nb z.1 z.2) with ⟨a', b'⟩
  rw [hv, hu] at hs; rw [hv] at h1; rw [hu] at h2
  unfold Stp at hs
  simp only at hs h1 h2
  rcases hs with ⟨rfl, hs | hs⟩ | ⟨rfl, hs | hs⟩
  · refine ⟨swp (trn N (swp φ)), h.swp.trn.swp, N - b, a, ?_, hq, by omega, ?_⟩
    · simp [swp, trn, hv]
    · simp only [swp, trn, hu]; ext <;> simp only; omega
  · refine ⟨swp φ, h.swp, b, a, by simp [swp, hv], hq, by omega, ?_⟩
    simp only [swp, hu]; ext <;> simp only; omega
  · refine ⟨swp (trn N φ), h.trn.swp, N - a, b, by simp [swp, trn, hv], hq, by omega, ?_⟩
    simp only [swp, trn, hu]; ext <;> simp only; omega
  · refine ⟨φ, h, a, b, hv, hq, by omega, ?_⟩
    rw [hu]; ext <;> simp only; omega

/-- The right table continues the line at an interior node. -/
theorem line_step (h : Chart G N F φ) {x y : ℕ} {z : V × ℕ} (hz : Ln G φ x y z)
    (h4 : G.deg z.1 = 4) : Ln G φ (x + 1) y (gF G F z) := by
  obtain ⟨h1, h2, h3, h5⟩ := hz
  have hs := h.str z.1 z.2 h4 (by omega)
  have hp : app F z.2 (G.rv z.1 z.2) < G.deg z.1 := by rw [h4]; exact app_lt _ _ _
  unfold gF
  rw [ite_eq_left h4]
  rw [h1, h5] at hs
  refine ⟨?_, G.rval _ _ hp, by omega, ?_⟩
  · simp only at hs; simp only [go]; ext <;> simp only <;> omega
  · simp only [go, G.rsp _ _ hp, h1]; simp

/-- A straight walk of `N` steps reaches the boundary. -/
theorem line_hits (h : Chart G N F φ) {L : ℕ} (hL : N ≤ L) {z : ℕ → V × ℕ}
    (hq : (z 0).2 < G.deg (z 0).1)
    (hz : ∀ u < L, G.deg (z u).1 = 4 → z (u + 1) = gF G F (z u)) :
    ∃ u ≤ L, G.deg (z u).1 ≠ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨χ, hχ, x, y, hl⟩ := line_exists h hq
  have : ∀ u ≤ L, Ln G χ (x + u) y (z u) := by
    intro u
    induction u with
    | zero => intro _; exact hl
    | succ u ih =>
      intro hu
      rw [hz u (by omega) (hc u (by omega))]
      exact line_step hχ (ih (by omega)) (hc u (by omega))
  have h1 := (this L le_rfl).1
  have h2 := hχ.le (z L).1
  have h3 := (this 0 (by omega)).2.2.1
  rw [h1] at h2
  simp only at h2; omega

/-! ## The table schedule -/

/-- A periodic enumeration of the tables; the period is kept behind an existential so that it
is never evaluated. -/
theorem exists_tab : ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Tab, ∀ F, ∃ j < n, ∀ i, f (n * i + j) = F := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Tab
  have hn : 0 < n := Fin.pos (e fun _ _ => 0)
  refine ⟨n, hn, fun j => e.symm ⟨j % n, Nat.mod_lt _ hn⟩,
    fun F => ⟨(e F).val, (e F).isLt, fun i => ?_⟩⟩
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (e F).isLt

/-- The number of tables. -/
noncomputable def nT : ℕ := Classical.choose exists_tab
/-- There is at least one table. -/

theorem nT_pos : 0 < nT := (Classical.choose_spec exists_tab).1

/-- The table of index `j` (periodic, of period `nT`). -/
noncomputable def tab : ℕ → Tab := Classical.choose (Classical.choose_spec exists_tab).2

/-- Every table has an index below `nT`, periodically. -/
theorem tab_surj (F : Tab) : ∃ j < nT, ∀ i, tab (nT * i + j) = F :=
  Classical.choose_spec (Classical.choose_spec exists_tab).2 F

/-- The table used at time `t` of a search: windows of doubling length, one per table. -/
noncomputable def dv (t : ℕ) : Tab := tab (t / 2 ^ Nat.log 2 (t / nT))

/-- The schedule `dv` uses the table `F` for `L` consecutive steps within the first `4 nT L`. -/
theorem dv_window (F : Tab) {L : ℕ} (hL : 1 ≤ L) :
    ∃ t0, t0 + L ≤ 4 * nT * L ∧ ∀ u < L, dv (t0 + u) = F := by
  obtain ⟨j, hj, hF⟩ := tab_surj F
  obtain ⟨i, hi1, hi2⟩ : ∃ i, L ≤ 2 ^ i ∧ 2 ^ i ≤ 2 * L := by
    refine ⟨Nat.log 2 L + 1, (Nat.lt_pow_succ_log_self (by norm_num) L).le, ?_⟩
    have := Nat.pow_log_le_self 2 (x := L) (by omega)
    rw [pow_succ]; omega
  have hp : 0 < 2 ^ i := by positivity
  generalize hP : 2 ^ i = P at *
  have h0 := nT_pos
  generalize hC : nT = C at *
  have hb : (C + j) * P + P ≤ 2 * C * P := by
    have := Nat.mul_le_mul_right P (show C + j + 1 ≤ 2 * C by omega)
    rwa [Nat.succ_mul] at this
  refine ⟨(C + j) * P, ?_, fun u hu => ?_⟩
  · have := Nat.mul_le_mul_left (2 * C) hi2
    have e : 2 * C * (2 * L) = 4 * C * L := by ring
    omega
  · have hlog : Nat.log 2 (((C + j) * P + u) / C) = i := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, ?_⟩)]
      · rw [pow_succ, hP]
        constructor
        · rw [Nat.le_div_iff_mul_le h0]
          have := Nat.mul_le_mul_right P (show C ≤ C + j by omega)
          rw [Nat.mul_comm P C]; omega
        · rw [Nat.div_lt_iff_lt_mul h0]
          have e : P * 2 * C = 2 * C * P := by ring
          omega
      · have : C ≤ (C + j) * P + u := by
          have := Nat.mul_le_mul (show C ≤ C + j by omega) hp
          omega
        have := Nat.div_pos this h0
        omega
    unfold dv
    rw [hC, hlog, hP, Nat.mul_comm (C + j) P, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega),
      Nat.add_zero]
    simpa using hF 1

/-- **The search reaches the boundary** in `O(N)` steps. -/
theorem search_hits (h : Chart G N F φ) {z : ℕ → V × ℕ} (hq : (z 0).2 < G.deg (z 0).1)
    (hz : ∀ u < 4 * nT * (N + 1), (∀ u' ≤ u, G.deg (z u').1 = 4) → z (u + 1) = gF G (dv u) (z u)) :
    ∃ u ≤ 4 * nT * (N + 1), G.deg (z u).1 ≠ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨t0, ht, hw⟩ := dv_window F (L := N + 1) (by omega)
  have hval : ∀ u ≤ t0, (z u).2 < G.deg (z u).1 := by
    intro u
    induction u with
    | zero => intro _; exact hq
    | succ u ih =>
      intro hu
      rw [hz u (by omega) (fun u' _ => hc u' (by omega))]
      exact gF_valid (ih (by omega))
  obtain ⟨u, hu, hd⟩ := line_hits h (L := N + 1) (by omega) (z := fun u => z (t0 + u))
    (hval t0 le_rfl) (fun u hu _ => by
      have := hz (t0 + u) (by omega) (fun u' _ => hc u' (by omega))
      rwa [hw u hu] at this)
  exact hd (hc _ (by omega))

/-! ## The column -/

/-- A step along any table stays or goes to a neighbour. -/
theorem gF_stp (h : Chart G N F φ) (F' : Tab) (z : V × ℕ) :
    (gF G F' z).1 = z.1 ∨ Stp (φ z.1) (φ (gF G F' z).1) := by
  unfold gF
  split_ifs with h4
  · exact Or.inr (h.stp (by rw [h4]; exact app_lt _ _ _))
  · exact Or.inl rfl

/-- If a walk of `K` steps from the row `1` ends in the row `1 + K`, it went straight. -/
theorem column_back (h : Chart G N F φ) (F' : Tab) {a a' K : ℕ} {z : V × ℕ}
    (hz : φ z.1 = (a, 1)) (he : φ ((gF G F')^[K] z).1 = (a', 1 + K)) :
    ∀ k ≤ K, φ ((gF G F')^[k] z).1 = (a, 1 + k) := by
  have hstep : ∀ k, (φ ((gF G F')^[k + 1] z).1 = φ ((gF G F')^[k] z).1) ∨
      Stp (φ ((gF G F')^[k] z).1) (φ ((gF G F')^[k + 1] z).1) := by
    intro k
    rw [Function.iterate_succ_apply']
    exact (gF_stp h F' _).imp (congrArg φ) id
  have hup : ∀ k, (φ ((gF G F')^[k] z).1).2 ≤ 1 + k := by
    intro k
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      rcases hstep k with h1 | h1
      · rw [h1]; omega
      · unfold Stp at h1; omega
  have hdn : ∀ d ≤ K, 1 + K ≤ (φ ((gF G F')^[K - d] z).1).2 + d := by
    intro d
    induction d with
    | zero => intro _; simp [he]
    | succ d ih =>
      intro hd
      have h2 := ih (by omega)
      have h1 := hstep (K - (d + 1))
      rw [show K - (d + 1) + 1 = K - d by omega] at h1
      rcases h1 with h1 | h1
      · rw [h1] at h2; omega
      · unfold Stp at h1; omega
  intro k
  induction k with
  | zero => intro _; simpa using hz
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hup (k + 1)
    have h3 := hdn (K - (k + 1)) (by omega)
    rw [show K - (K - (k + 1)) = k + 1 by omega] at h3
    rcases hstep k with h4 | h4
    · rw [h4, h1] at h3; simp only at h3; omega
    · rw [h1] at h4; unfold Stp at h4; simp only at h4
      ext <;> simp only <;> omega

/-- With the table of the grid the walk goes up the column. -/
theorem column_true (h : Chart G N F φ) {a : ℕ} (h0 : 0 < a) (ha : a < N) {z : V × ℕ}
    (hz : φ z.1 = (a, 1)) (hq : z.2 < G.deg z.1) (hb : φ (G.nb z.1 z.2) = (a, 0)) :
    ∀ k ≤ N - 1, φ ((gF G F)^[k] z).1 = (a, 1 + k) := by
  have key : ∀ k ≤ N - 1, Ln G (swp φ) (1 + k) a ((gF G F)^[k] z) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp [swp, hz], hq, by omega, by simp [swp, hb]⟩
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine line_step h.swp h1 ?_
      have := h.swp.deg_eq ((gF G F)^[k] z).1
      rw [h1.1] at this; rw [this]; simp only; split_ifs <;> omega
  intro k hk
  have := (key k hk).1
  simp only [swp, Prod.mk.injEq] at this
  ext <;> simp only <;> omega

end

end MobilityMatters.Survey.Dispersion.CrashGridWalk
